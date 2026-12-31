-- Suppress duplicate DSP writes. The next call receives the second result.
return function(command, channel, gain, last, write)
    if command ~= last then
        write(channel, command)
    end
    return command, command
end
